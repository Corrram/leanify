import GapSumAssociationRestrictions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSumAssociationRestrictions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSumAssociationRestrictions "article.tex" using GapSumAssociationRestrictions.Proofs
