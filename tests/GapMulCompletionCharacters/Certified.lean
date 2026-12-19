import GapMulCompletionCharacters.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMulCompletionCharacters.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMulCompletionCharacters "article.tex" using GapMulCompletionCharacters.Proofs
