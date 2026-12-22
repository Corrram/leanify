import GapUnblockJB551.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB551.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB551 "article.tex" using GapUnblockJB551.Proofs
