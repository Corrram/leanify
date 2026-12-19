import GapPseudofunctorCompositeTests.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPseudofunctorCompositeTests.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPseudofunctorCompositeTests "article.tex" using GapPseudofunctorCompositeTests.Proofs
