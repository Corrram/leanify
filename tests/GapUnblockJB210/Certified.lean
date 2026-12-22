import GapUnblockJB210.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB210.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB210 "article.tex" using GapUnblockJB210.Proofs
