import GapUnblockJB1989.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1989.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1989 "article.tex" using GapUnblockJB1989.Proofs
