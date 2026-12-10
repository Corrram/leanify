import GapMiscMP3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMiscMP3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMiscMP3 "article.tex" using GapMiscMP3.Proofs
