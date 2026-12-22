import GapSpectralSequence.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSpectralSequence.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSpectralSequence "article.tex" using GapSpectralSequence.Proofs
