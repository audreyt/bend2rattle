import Base
import ./kernel.bend as K

law no_send_without_approval:
  for proposal: K.Proposal
  {K.decide(proposal, K.Pending{}) == K.Hold{} : K.Decision}

law wait_stays_put:
  for approval: K.Approval
  {K.decide(K.SuggestWait{}, approval) == K.Hold{} : K.Decision}

law approved_send:
  {K.decide(K.SuggestSend{}, K.Approved{}) == K.PermitSend{} : K.Decision}
