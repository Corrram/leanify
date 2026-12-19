import GapInitialSegmentColimits.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInitialSegmentColimits.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInitialSegmentColimits "article.tex" using GapInitialSegmentColimits.Proofs
