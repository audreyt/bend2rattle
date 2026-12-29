import Base

type Row is Data:
  Row{n: Nat}

def turned(rows: List<&2, Row>) -> List<&2, Row>:
  List.reverse(&2, Row, rows)

def first(rows: List<&2, Row>) -> Nat:
  match rows:
    case Nil{}:
      0n
    case Con{Row{n}, more}:
      n
