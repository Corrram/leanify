import GapUnblockJB885.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB885.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB885 "article.tex" using GapUnblockJB885.Proofs
