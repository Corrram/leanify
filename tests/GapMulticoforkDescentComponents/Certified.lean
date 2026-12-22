import GapMulticoforkDescentComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMulticoforkDescentComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMulticoforkDescentComponents "article.tex" using GapMulticoforkDescentComponents.Proofs
