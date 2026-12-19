import GapUnblockJB1864.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1864.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1864 "article.tex" using GapUnblockJB1864.Proofs
