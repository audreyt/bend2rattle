import Base
import ./LAWS.bend as L

def L.prefix_result(s, p):
  {==}

def L.empty_prefix(s):
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

def L.exact():
  {==}

def L.too_long():
  {==}

def L.suffix_only():
  {==}

def L.marked_tail():
  {==}

def L.past_nul():
  {==}

def L.escaped_text():
  {==}
