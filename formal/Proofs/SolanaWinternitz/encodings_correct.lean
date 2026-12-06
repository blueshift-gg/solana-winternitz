import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
import Proofs.SolanaWinternitz.Encodings.Lemmas
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem encodings_correct :
    (∀ T : U16, T.val ≤ 540 → EncodingModels (TargetSum T) (targetSum T.val)) ∧
    EncodingModels Checksum4 checksum4 ∧ EncodingModels Checksum8 checksum8 :=
  ⟨Encodings.models_targetSum, Encodings.models_checksum4, Encodings.models_checksum8⟩

end SolanaWinternitz
