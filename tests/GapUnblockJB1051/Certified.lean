import GapUnblockJB1051.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1051.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1051 "article.tex" using GapUnblockJB1051.Proofs
