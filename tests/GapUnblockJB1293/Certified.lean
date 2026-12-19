import GapUnblockJB1293.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1293.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1293 "article.tex" using GapUnblockJB1293.Proofs
