import GapUnblockJB576.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB576.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB576 "article.tex" using GapUnblockJB576.Proofs
