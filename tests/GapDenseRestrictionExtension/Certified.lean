import GapDenseRestrictionExtension.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDenseRestrictionExtension.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDenseRestrictionExtension "article.tex" using GapDenseRestrictionExtension.Proofs
