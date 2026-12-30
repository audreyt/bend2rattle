import Base
import ./kernel.bend as P

law empty:
  for capacity: Nat
  for grain: Nat
  {P.lanes(0n, capacity, grain) == 0n : Nat}

law below_grain:
  {P.lanes(2n, 4n, 3n) == 1n : Nat}

law wait_for_two:
  {P.lanes(5n, 4n, 3n) == 1n : Nat}

law split_at_two:
  {P.lanes(6n, 4n, 3n) == 2n : Nat}

law respect_limit:
  {P.lanes(9n, 2n, 1n) == 2n : Nat}

law no_idle_lane:
  {P.lanes(3n, 8n, 1n) == 3n : Nat}

law left_edge:
  {P.cut(11n, 3n, 0n) == 0n : Nat}

law uneven_cut:
  {P.cut(11n, 3n, 2n) == 7n : Nat}

law right_edge:
  {P.cut(11n, 3n, 3n) == 11n : Nat}

law quota_caps_host:
  {P.auto_workers(12n, 256n, 200000n, 100000n) == 2n : Nat}

law host_caps_quota:
  {P.auto_workers(2n, 256n, 800000n, 100000n) == 2n : Nat}

law caller_cap:
  {P.auto_workers(8n, 3n, 256n, 1n) == 3n : Nat}

law default_cap:
  {P.auto_workers(128n, 256n, 256n, 1n) == 8n : Nat}

law fractional_cpu:
  {P.auto_workers(8n, 256n, 50000n, 100000n) == 1n : Nat}

law auto_threshold:
  {P.default_grain(True{}) == 1024n : Nat}

law explicit_threshold:
  {P.default_grain(False{}) == 1n : Nat}
