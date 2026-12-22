import GapGradedRightUnitorNaturality.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGradedRightUnitorNaturality.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGradedRightUnitorNaturality "article.tex" using GapGradedRightUnitorNaturality.Proofs
