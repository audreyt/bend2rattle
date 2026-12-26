import Base
import ./kernel.bend as K

# Same suggestion, before and after the author approves this draft.
def main() -> K.Decision & K.Decision:
  (K.decide(K.SuggestSend{}, K.Pending{}), K.decide(K.SuggestSend{}, K.Approved{}))
