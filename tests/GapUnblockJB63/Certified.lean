import GapUnblockJB63.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB63.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB63 "article.tex" using GapUnblockJB63.Proofs
