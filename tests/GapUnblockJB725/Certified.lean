import GapUnblockJB725.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB725.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB725 "article.tex" using GapUnblockJB725.Proofs
