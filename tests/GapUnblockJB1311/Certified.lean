import GapUnblockJB1311.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1311.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1311 "article.tex" using GapUnblockJB1311.Proofs
