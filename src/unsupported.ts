export class Bend2RattleUnsupportedError extends Error {
  readonly context: string;
  constructor(context: string, message: string) {
    super(`[Bend2Rattle unsupported] ${context}: ${message}`);
    this.name = "Bend2RattleUnsupportedError";
    this.context = context;
  }
}
