import GapUnblockJB333.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB333.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB333 "article.tex" using GapUnblockJB333.Proofs
