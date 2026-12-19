import GapUnblockJB1074.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1074.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1074 "article.tex" using GapUnblockJB1074.Proofs
