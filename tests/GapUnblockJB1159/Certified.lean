import GapUnblockJB1159.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1159.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1159 "article.tex" using GapUnblockJB1159.Proofs
