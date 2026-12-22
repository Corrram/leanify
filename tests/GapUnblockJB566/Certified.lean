import GapUnblockJB566.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB566.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB566 "article.tex" using GapUnblockJB566.Proofs
