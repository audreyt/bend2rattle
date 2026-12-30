// not Bend: the types of the module that Bend emits from kernel.bend.
declare const retention: {
  keep(marker: boolean, legacy: boolean, same: boolean): boolean;
  keep_stale(input: boolean, marker: boolean, legacy: boolean, same: boolean): boolean;
  refuse_write(equal: boolean, recorded: boolean, input: boolean, marker: boolean, legacy: boolean, same: boolean): boolean;
};
export default retention;
