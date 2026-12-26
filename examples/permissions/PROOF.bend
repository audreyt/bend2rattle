import Base
import ./kernel.bend as K
import ./LAWS.bend as L

def L.no_send_without_approval(proposal):
  match proposal:
    case K.SuggestWait{}:
      {==}
    case K.SuggestSend{}:
      {==}

def L.wait_stays_put(approval):
  {==}

def L.approved_send():
  {==}
