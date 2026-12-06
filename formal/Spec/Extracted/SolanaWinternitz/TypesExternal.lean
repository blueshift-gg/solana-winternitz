-- Hand-written models of the types Aeneas left as axioms (TypesExternal_Template.lean).
-- Trusted: see formal/README.md, Trusted.
import Aeneas
open Aeneas Aeneas.Std

namespace solana_winternitz

/-- `solana_winternitz::hash::Keccak256`, a unit struct in an opaque module. No claim
mentions it: the claims hold for every `Hash` implementation. -/
def hash.Keccak256 : Type := Unit

end solana_winternitz
