@echo off
setlocal
cd /d "%~dp0"
if not defined DAFNY set "DAFNY=%USERPROFILE%\Downloads\dafny-4.11.0-x64-windows-2022\dafny\Dafny.exe"
if not exist "%DAFNY%" (echo Set DAFNY to the full executable path.& exit /b 2)
if exist M4Kernel-py rmdir /s /q M4Kernel-py
"%DAFNY%" verify M4Kernel.dfy --isolate-assertions --verification-time-limit 120 > verification_kernel.log 2>&1
if errorlevel 1 (type verification_kernel.log & exit /b 1)
type verification_kernel.log
"%DAFNY%" build --target:py --isolate-assertions --verification-time-limit 120 M4Kernel.dfy > build_verified.log 2>&1
if errorlevel 1 (type build_verified.log & exit /b 1)
set M4_TEST_BACKEND=dafny
python -m unittest -v test_costfunction > dafny_execution_tests.log 2>&1
if errorlevel 1 (type dafny_execution_tests.log & exit /b 1)
type dafny_execution_tests.log
echo KERNEL VERIFICATION AND COMPILED REGRESSION PASSED - PYTHON ADAPTER NOT FORMALLY VERIFIED
