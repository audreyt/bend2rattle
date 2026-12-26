import Base
import ./LAWS.bend as L
import ./kernel.bend as K

def L.one_slot(t):
  match t:
    case K.Start{}:
      {==}
    case K.Update{_, _}:
      {==}
    case K.Other{prior}:
      L.one_slot(prior)

def L.update_lands(r, t):
  {==}

def L.unrelated_keeps_revision(t):
  {==}
