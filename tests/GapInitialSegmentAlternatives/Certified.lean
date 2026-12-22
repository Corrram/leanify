import GapInitialSegmentAlternatives.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInitialSegmentAlternatives.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInitialSegmentAlternatives "article.tex" using GapInitialSegmentAlternatives.Proofs
