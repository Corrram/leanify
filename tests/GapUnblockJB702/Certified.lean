import GapUnblockJB702.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB702.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB702 "article.tex" using GapUnblockJB702.Proofs
