import GapUnblockJB988.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB988.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB988 "article.tex" using GapUnblockJB988.Proofs
