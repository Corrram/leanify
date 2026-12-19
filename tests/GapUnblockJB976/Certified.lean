import GapUnblockJB976.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB976.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB976 "article.tex" using GapUnblockJB976.Proofs
