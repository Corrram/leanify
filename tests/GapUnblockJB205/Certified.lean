import GapUnblockJB205.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB205.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB205 "article.tex" using GapUnblockJB205.Proofs
