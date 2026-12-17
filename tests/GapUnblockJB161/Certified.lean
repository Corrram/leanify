import GapUnblockJB161.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB161.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB161 "article.tex" using GapUnblockJB161.Proofs
