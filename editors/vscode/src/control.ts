import type { Found } from "./finding";

/** One running language server and its client. */
export interface Session {
  start(): Promise<void>;
  dispose(): Promise<void>;
}

/** What the control needs of the editor. */
export interface Host {
  find(): Found;
  open(command: string): Session;
  showProblem(problem: string): void;
  log(line: string): void;
}

/** How long a start may still take once another step waits, in ms: as long as the client gives a stop. */
const PATIENCE = 2_000;

/** Starts and stops the server, one step at a time. */
export class ServerControl {
  readonly #host: Host;
  readonly #patience: number;
  /** The steps asked for and not begun. */
  #waiting = 0;
  /** Called when a step is asked for while a server starts. */
  #hurry: () => void = () => undefined;
  #session: Session | undefined;
  #last: Promise<void> = Promise.resolve();

  constructor(host: Host, patience = PATIENCE) {
    this.#host = host;
    this.#patience = patience;
  }

  restart(): Promise<void> {
    return this.#next(async () => {
      await this.#close();
      const found = this.#host.find();
      if ("problem" in found) {
        this.#host.log(found.problem);
        this.#host.showProblem(found.problem);
        return;
      }
      this.#host.log(`Starting ${found.command}, from ${found.source}`);
      this.#session = this.#host.open(found.command);
      await this.#start(this.#session);
    });
  }

  stop(): Promise<void> {
    return this.#next(() => this.#close());
  }

  /**
   * Waits for the start, which ends only when the server answers or its
   * process does. A server that does neither must not hold up the next step.
   */
  async #start(session: Session): Promise<void> {
    let timer: ReturnType<typeof setTimeout> | undefined;
    const givenUp = new Promise<void>((resolve) => {
      this.#hurry = () => {
        timer ??= setTimeout(() => {
          this.#host.log("The start is given up: the server does not answer.");
          resolve();
        }, this.#patience);
      };
    });
    if (this.#waiting > 0) this.#hurry();
    // The client itself tells the user of a failed start.
    const started = session.start().catch((error: unknown) => this.#host.log(`The start failed: ${String(error)}`));
    await Promise.race([started, givenUp]);
    clearTimeout(timer);
    this.#hurry = () => undefined;
  }

  async #close(): Promise<void> {
    const session = this.#session;
    this.#session = undefined;
    await session?.dispose().catch((error: unknown) => this.#host.log(`The stop failed: ${String(error)}`));
  }

  #next(step: () => Promise<void>): Promise<void> {
    this.#waiting += 1;
    this.#hurry();
    this.#last = this.#last.then(() => {
      this.#waiting -= 1;
      return step();
    });
    return this.#last;
  }
}
