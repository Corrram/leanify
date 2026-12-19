import GapUnblockJB1209.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1209.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1209 "article.tex" using GapUnblockJB1209.Proofs
