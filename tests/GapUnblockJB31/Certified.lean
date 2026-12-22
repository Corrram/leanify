import GapUnblockJB31.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB31.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB31 "article.tex" using GapUnblockJB31.Proofs
