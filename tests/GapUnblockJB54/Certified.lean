import GapUnblockJB54.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB54.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB54 "article.tex" using GapUnblockJB54.Proofs
