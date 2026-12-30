import Base

# Which module of this repository may reach which other one.
#
# `zone` places a path from the repository root, or a name such as node:fs, and
# `allowed` decides on the two zones alone. scripts/boundary/edges.ts finds the
# edges and has no rule of its own. It writes `*` for a part of a path that it
# cannot read, `.` for the root, and bend:compiler for the pinned Bend compiler.

type Zone is Data:
  Src{}
  Checker{}
  # checker/roundtrip.ts and checker/law_limits.ts: the only ways into the core.
  Gate{}
  Core{}
  Scripts{}
  # scripts/trusted-lines.ts reads the core as text to count its lines, and
  # the generated boundary.mjs has to spell its name. Neither imports it.
  Counter{}
  Examples{}
  Boot{}
  Test{}
  # Files at the root that the package ships.
  Shipped{}
  Docs{}
  # The modules of Bun itself, and the Bend compiler that the lock pins.
  Runtime{}
  # The root as a whole, a scratch directory that a Mathlib test makes there,
  # or a name that is only known at run time.
  Open{}
  Unknown{}

def pick(hit: Bool, yes: Zone, no: Zone) -> Zone:
  match hit:
    case True{}:
      yes
    case False{}:
      no

# The slash lets a directory count as one that is named without it.
def under(path: String, start: String) -> Bool:
  String.starts_with(String.append(path, "/"), start)

def area(+path: String) -> Zone:
  pick(under(path, "checker/core/"), Core{},
    pick(under(path, "checker/"), Checker{},
      pick(under(path, "src/"), Src{},
        pick(under(path, "scripts/"), Scripts{},
          pick(under(path, "examples/"), Examples{},
            pick(under(path, "boot/"), Boot{},
              pick(under(path, "docs/"), Docs{},
                pick(under(path, "node:"), Runtime{},
                  pick(under(path, "bun:"), Runtime{},
                    pick(under(path, ".mathlib-"), Open{},
                      pick(under(path, "*"), Open{}, Unknown{})))))))))))

def file(+path: String) -> Zone:
  pick(String.eq(path, "checker/roundtrip.ts"), Gate{},
    pick(String.eq(path, "checker/law_limits.ts"), Gate{},
      pick(String.eq(path, "scripts/trusted-lines.ts"), Counter{},
        pick(String.eq(path, "scripts/boundary/boundary.mjs"), Counter{},
          pick(String.eq(path, "package.json"), Shipped{},
            pick(String.eq(path, "bend-compiler.lock.json"), Shipped{},
              pick(String.eq(path, "antt.lock.json"), Shipped{},
                pick(String.eq(path, "CHANGELOG.md"), Shipped{},
                  pick(String.eq(path, "README.md"), Docs{},
                    pick(String.eq(path, "bun"), Runtime{},
                      pick(String.eq(path, "bend:compiler"), Runtime{},
                        pick(String.eq(path, "."), Open{}, area(path)))))))))))))

# This is `.test.ts` read from the end: b2r's core has no String.ends_with yet.
def is_test(path: String) -> Bool:
  String.starts_with(String.reverse(path), "st.tset.")

def zone(+path: String) -> Zone:
  pick(is_test(path), Test{}, file(path))

# What the unpublished tools reach: all but the core.
def tool(to: Zone) -> Bool:
  match to:
    case Core{}:
      False{}
    case Unknown{}:
      False{}
    case _:
      True{}

def allowed(from: Zone, to: Zone) -> Bool:
  match from to:
    case _ Unknown{}:
      False{}
    case Test{} _:
      True{}
    case Src{} Src{}:
      True{}
    case Src{} Checker{}:
      True{}
    case Src{} Gate{}:
      True{}
    case Src{} Shipped{}:
      True{}
    case Src{} Runtime{}:
      True{}
    case Checker{} Checker{}:
      True{}
    case Checker{} Gate{}:
      True{}
    case Checker{} Shipped{}:
      True{}
    case Checker{} Runtime{}:
      True{}
    case Gate{} Core{}:
      True{}
    case Gate{} Checker{}:
      True{}
    case Gate{} Gate{}:
      True{}
    case Gate{} Shipped{}:
      True{}
    case Gate{} Runtime{}:
      True{}
    case Core{} Core{}:
      True{}
    case Core{} Checker{}:
      True{}
    case Core{} Gate{}:
      True{}
    case Core{} Shipped{}:
      True{}
    case Core{} Runtime{}:
      True{}
    case Counter{} Core{}:
      True{}
    case Counter{} to:
      tool(to)
    case Scripts{} to:
      tool(to)
    case Examples{} to:
      tool(to)
    case Boot{} to:
      tool(to)
    case _ _:
      False{}

def edge(from: String, to: String) -> Bool:
  allowed(zone(from), zone(to))
