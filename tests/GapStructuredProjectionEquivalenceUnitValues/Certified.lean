import GapStructuredProjectionEquivalenceUnitValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapStructuredProjectionEquivalenceUnitValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapStructuredProjectionEquivalenceUnitValues "article.tex" using GapStructuredProjectionEquivalenceUnitValues.Proofs
