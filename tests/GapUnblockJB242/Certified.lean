import GapUnblockJB242.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB242.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB242 "article.tex" using GapUnblockJB242.Proofs
