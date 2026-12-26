import Base

type Proposal is Data:
  SuggestWait{}
  SuggestSend{}

type Approval is Data:
  Pending{}
  Approved{}

type Decision is Data:
  Hold{}
  PermitSend{}

# The model supplies the proposal. Only the host supplies approval.
def decide(proposal: Proposal, approval: Approval) -> Decision:
  match proposal:
    case SuggestWait{}:
      Hold{}
    case SuggestSend{}:
      match approval:
        case Pending{}:
          Hold{}
        case Approved{}:
          PermitSend{}
