import GapFreeGroupBasisChanges.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFreeGroupBasisChanges.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFreeGroupBasisChanges "article.tex" using GapFreeGroupBasisChanges.Proofs
