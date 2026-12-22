import GapUnblockJB756.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB756.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB756 "article.tex" using GapUnblockJB756.Proofs
