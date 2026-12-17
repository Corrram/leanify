import GapUnblockJB168.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB168.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB168 "article.tex" using GapUnblockJB168.Proofs
