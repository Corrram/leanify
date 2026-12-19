import GapUnblockJB730.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB730.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB730 "article.tex" using GapUnblockJB730.Proofs
