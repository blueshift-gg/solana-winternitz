import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
import Proofs.SolanaWinternitz.Encodings.Checksum
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem encodings_correct :
    (∀ T : U16, T.val ≤ 540 → EncodingModels (TargetSum T) (targetSum T.val)) ∧
    EncodingModels
      encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867 checksum4 ∧
    EncodingModels
      encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834 checksum8 :=
  ⟨Encodings.models_targetSum, Encodings.models_checksum4, Encodings.models_checksum8⟩

end SolanaWinternitz
