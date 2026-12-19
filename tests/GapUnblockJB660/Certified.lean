import GapUnblockJB660.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB660.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB660 "article.tex" using GapUnblockJB660.Proofs
