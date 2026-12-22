import GapUnblockJB44.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB44.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB44 "article.tex" using GapUnblockJB44.Proofs
