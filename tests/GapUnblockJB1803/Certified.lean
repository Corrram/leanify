import GapUnblockJB1803.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1803.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1803 "article.tex" using GapUnblockJB1803.Proofs
