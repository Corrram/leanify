import GapUnblockJB156.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB156.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB156 "article.tex" using GapUnblockJB156.Proofs
