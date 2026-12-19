import GapPullingBackModuleCharacters.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPullingBackModuleCharacters.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPullingBackModuleCharacters "article.tex" using GapPullingBackModuleCharacters.Proofs
