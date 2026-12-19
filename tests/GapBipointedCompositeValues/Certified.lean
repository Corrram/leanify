import GapBipointedCompositeValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBipointedCompositeValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBipointedCompositeValues "article.tex" using GapBipointedCompositeValues.Proofs
